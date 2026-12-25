import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.default-not-restored'],
	description: 'Once the parent has passed a value other than undefined, the prop becomes undefined (not the default) when the parent passes undefined, also when the child did not read the prop in between',
	kind: 'runtime',
	html: '<button>give</button><button>clear</button><button>show</button>',
	test({ target, assert, flushSync }) {
		for (const button of target.querySelectorAll('button')) {
			button.click();
			flushSync();
		}
		assert.htmlEqual(target.innerHTML, '<p></p><button>give</button><button>clear</button><button>show</button>');
	}
});
