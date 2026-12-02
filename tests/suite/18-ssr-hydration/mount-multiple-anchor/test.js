import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.mount.multiple'],
	description: 'A second root instance mounted with an anchor inside the content of a first one is inserted before the anchor; both are independent, and unmounting each removes only its own nodes, keeping the other content of the target',
	kind: 'runtime',
	modes: ['client'],
	test({ module, target, assert }) {
		const steps = module.run(target);
		assert.htmlEqual(steps[0], '<hr><button>b 0</button><span>b</span><button>a 0</button><span>a</span>');
		assert.htmlEqual(steps[1], '<hr><button>b 0</button><span>b</span><button>a 1</button><span>a</span>');
		assert.htmlEqual(steps[2], '<hr><button>a 1</button><span>a</span>');
		assert.htmlEqual(steps[3], '<hr><button>a 2</button><span>a</span>');
		assert.htmlEqual(steps[4], '<hr>');
	}
});
