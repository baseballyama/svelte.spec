import { defineTest } from '#harness';

const ALIAS = {"formnovalidate": "formNoValidate", "ismap": "isMap", "nomodule": "noModule", "playsinline": "playsInline", "readonly": "readOnly", "novalidate": "noValidate", "allowfullscreen": "allowFullscreen", "disablepictureinpicture": "disablePictureInPicture", "disableremoteplayback": "disableRemotePlayback"};

/** @param {Element} root @param {import('node:assert/strict')} assert */
function check_server(root, assert) {
	for (const group of root.querySelectorAll('[data-name]')) {
		const name = /** @type {string} */ (group.getAttribute('data-name'));
		const [on, off] = name === 'selected' ? [...group.querySelectorAll('option')].slice(1) : [...group.children];
		assert.equal(on.getAttribute(name), '', name);
		assert.equal(off.hasAttribute(name), false, name);
	}
}

export default defineTest({
	spec: ['attr.runtime.boolean', 'attr.server.boolean', 'attr.runtime.property'],
	description: 'Each boolean attribute name with an expression value: the client applies it through the property of the same name (or of the alias table) and server rendering outputs name="" for true and nothing for false',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert, mode }) => {
		for (const group of target.querySelectorAll('[data-name]')) {
			const name = /** @type {string} */ (group.getAttribute('data-name'));
			const [on, off] = name === 'selected' ? [...group.querySelectorAll('option')].slice(1) : [...group.children];
			const prop = ALIAS[name] ?? name;
			assert.equal(/** @type {any} */ (on)[prop], true, name);
			if (mode === 'client') assert.equal(!!(/** @type {any} */ (off)[prop]), false, name);
		}
	},
	testServer: ({ html, assert }) => {
		const root = document.createElement('div');
		root.innerHTML = html;
		check_server(root, assert);
	}
});
