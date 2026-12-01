import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.mount.multiple'],
	description: 'Two root instances mounted in the same target are independent; unmounting one removes only its nodes',
	kind: 'runtime',
	modes: ['client'],
	test({ module, target, assert }) {
		const steps = module.run(target);
		assert.htmlEqual(steps[0], '<button>a 0</button><button>b 0</button>');
		assert.htmlEqual(steps[1], '<button>a 0</button><button>b 1</button>');
		assert.htmlEqual(steps[2], '<button>b 1</button>');
		assert.htmlEqual(steps[3], '');
	}
});
