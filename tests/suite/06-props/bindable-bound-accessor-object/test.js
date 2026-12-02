import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.bound.read', 'bindable.bound.write', 'bindable.unbound.local', 'props.reassign.parent-wins'],
	description: 'Binding to a property of a plain object whose accessors read and write state is two-way; the unbound instance diverges locally until the parent value changes (ported from runtime-runes/props-bound-to-normal)',
	kind: 'runtime',
	html: '<button>0</button><button>0</button><button>0</button>',

	test({ target, assert, flushSync }) {
		const [btn1, btn2, btn3] = target.querySelectorAll('button');
		btn1.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>1</button><button>1</button>');
		btn3.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>1</button><button>0</button>');
		btn2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>0</button><button>0</button><button>0</button>');
	}
});
