import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.server.hydrate"],
	description: "Hydration hydrates the DOM around a component that uses a custom renderer and creates the content of the component",
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
		modes: ['hydrate'],
		html: '<button>1</button> <div><custom-root></custom-root></div>',
		test({ assert, target, flushSync }) {
			const button = target.querySelector('button');
			assert.equal(serialize(target), '<button>1</button> <div><custom-root><box>1</box></custom-root></div>');
			button.click();
			flushSync();
			assert.equal(target.querySelector('button'), button);
			assert.equal(serialize(target), '<button>2</button> <div><custom-root><box>2</box></custom-root></div>');
		}
});
