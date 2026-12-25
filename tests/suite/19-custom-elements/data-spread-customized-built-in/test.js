import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.is-attribute', 'ce.data.spread'],
	description: "A spread property of a customized built-in element (a regular element with a static is attribute) is assigned to the setter of the element, as an attribute is (client only: custom element registry)",
	kind: 'runtime',
	modes: ['client'],
	html: '<button is="fancy-spread-button">attribute</button><button is="fancy-spread-button">spread</button>',
});
