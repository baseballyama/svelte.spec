import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.setter', 'ce.data.undefined-primitive'],
	description: 'SetterNames includes setters inherited from HTMLElement.prototype (hidden, lang), so a valueless hidden on a defined element is assigned as the property (attribute "") while an element that is not defined gets hidden="true"; innerText and innerHTML are excluded even when the class declares an innerHTML setter, so they are set as attributes and that setter is not called (client and hydrate: the client values are applied regardless of the server attributes)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, target }) {
		const def = target.querySelector('ce-t-setter-names');
		const undef = target.querySelector('ce-t-setter-names-undefined');
		assert.equal(def.hidden, true);
		assert.equal(def.getAttribute('hidden'), '');
		assert.equal(def.getAttribute('lang'), 'fr');
		assert.equal(def.getAttribute('innertext'), 't');
		assert.equal(def.getAttribute('innerhtml'), 'h');
		assert.deepEqual(def.calls, []);
		assert.equal(undef.getAttribute('hidden'), 'true');
	}
});
