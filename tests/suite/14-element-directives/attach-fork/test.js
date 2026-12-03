import { defineTest } from '#harness';

const off = '<button>fork</button><button>commit</button><p>key</p><p>tag</p>';
const on =
	'<button>fork</button><button>commit</button><p data-attached="true">key</p><p data-attached="true">tag</p>';

export default defineTest({
	spec: ['attach.change', 'attach.to-falsy', 'attach.key.update'],
	description: 'A change of an attach tag value and of an attachment-key value made inside fork() is not applied before the fork is committed, and is applied on commit; the same holds for the reverse change to a falsy value (client only: fork is unavailable on the server; ported from runtime-runes/async-fork-attributes)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: off,
	async test({ target, assert, tick }) {
		const [fork, commit] = target.querySelectorAll('button');
		fork.click();
		await tick();
		assert.htmlEqual(target.innerHTML, off);
		commit.click();
		await tick();
		assert.htmlEqual(target.innerHTML, on);
		fork.click();
		await tick();
		assert.htmlEqual(target.innerHTML, on);
		commit.click();
		await tick();
		assert.htmlEqual(target.innerHTML, off);
	}
});
