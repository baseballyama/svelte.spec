import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.mismatch-recover', 'hydrate.mismatch.trailing', 'hydrate.mismatch.warning'],
	description: 'A node after the content of the root instance is a hydration mismatch: hydration_mismatch is emitted in production mode, the whole target is emptied and the component mounted (hydrate only: tests a crafted target)',
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeWarnings: ['hydration_mismatch'],
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		const i = target.innerHTML.lastIndexOf('</button>') + '</button>'.length;
		d.innerHTML = '<span>before</span>' + target.innerHTML.slice(0, i) + '<i>x</i>' + target.innerHTML.slice(i) + '<span>after</span>';
		document.body.appendChild(d);
		const p = d.querySelector('p');
		const exports = hydrate(Self, { target: d });
		flushSync();
		assert.htmlEqual(d.innerHTML, '<p class="a">L</p> <button>0</button>');
		assert.notEqual(d.querySelector('p'), p);
		assert.equal(exports.hello(), 'hi L');
		// the exports are those of the mounted instance, not of the failed attempt
		assert.equal(exports.paragraph(), d.querySelector('p'));
		d.querySelector('button').click();
		flushSync();
		assert.htmlEqual(d.innerHTML, '<p class="a">L</p> <button>1</button>');
		await unmount(exports);
		d.remove();
	}
});
