import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.fulfilled', 'await.rejected', 'await.then-update'],
	description: 'Switching between promises that settle immediately or after a timer, fulfilled or rejected, ends with the branch of the latest promise and its value (svelte test await-immediate-fulfilled)',
	kind: 'runtime',
	html: '<button>resolve now</button><button>resolve later</button><button>reject now</button><button>reject later</button><p>resolved []</p>',
	ssrHtml: '<button>resolve now</button><button>resolve later</button><button>reject now</button><button>reject later</button><p>resolved []</p>',

	async test({ target, assert, tick }) {
		const [resolveNow, resolveLater, rejectNow, rejectLater] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		const timer = () => new Promise((r) => setTimeout(r, 5));

		rejectLater.click();
		await timer();
		assert.htmlEqual(p.innerHTML, 'err [Yeah]');

		resolveNow.click();
		await tick();
		await Promise.resolve();
		assert.htmlEqual(p.innerHTML, 'resolved [?]');

		resolveLater.click();
		await timer();
		assert.htmlEqual(p.innerHTML, 'resolved [OK]');

		rejectNow.click();
		await tick();
		await Promise.resolve();
		assert.htmlEqual(p.innerHTML, 'err [??]');
	}
});
