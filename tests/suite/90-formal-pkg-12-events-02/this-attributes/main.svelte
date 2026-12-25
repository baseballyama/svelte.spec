<script>
	import { called, dispatch, fn } from './calls.js';

	export const page = { dispatch, fn };

	let values = $state.raw({
		'window onwheel': fn('window-wheel'),
		'document onclick': fn('document'),
		'body ontouchstart': fn('body-touch'),
		'a onclick': fn('a'),
		'a onclickcapture': fn('a-capture'),
		'a onwheelcapture': fn('a-wheel-capture'),
		'b onwheel': fn('b-wheel'),
		'b ontouchstart': fn('b-touch'),
		'c onclick': fn('c'),
		'c onwheel': fn('c-wheel')
	});
	export function set(name, value) {
		values = { ...values, [name]: value };
	}
</script>

<svelte:window onclick={function (...args) { called('window', this, args); }} onwheel={values['window onwheel']} />
<svelte:document onclick={values['document onclick']} onclickcapture={function (...args) { called('document-capture', this, args); }} />
<svelte:body onclick={function (...args) { called('body', this, args); }} ontouchstart={values['body ontouchstart']} />
<div data-n="a" onclick={values['a onclick']} onclickcapture={values['a onclickcapture']} onwheel={function (...args) { called('a-wheel', this, args); }} onwheelcapture={values['a onwheelcapture']} ontouchstart={function (...args) { called('a-touch', this, args); }}>
	<div data-n="b" onclick={function (...args) { called('b', this, args); }} onclickcapture={function (...args) { called('b-capture', this, args); }} onwheel={values['b onwheel']} ontouchstart={values['b ontouchstart']}>
		<svelte:element this="p" data-n="c" onclick={values['c onclick']} onwheel={values['c onwheel']}>c</svelte:element>
	</div>
</div>
