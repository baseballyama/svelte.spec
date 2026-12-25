<script>
	import { events, fn } from './page.js';

	export const page = events;

	let values = $state.raw({
		'a onclick': null,
		'a onwheel': undefined,
		'a onmyeventcapture': fn('a 1'),
		'b onclick': fn('b 1'),
		'b onwheel': fn('b 1')
	});

	export function set(name, value) {
		values = { ...values, [name]: value };
	}
</script>

<div data-n="a" onclick={values['a onclick']} onwheel={values['a onwheel']} onmyeventcapture={values['a onmyeventcapture']}>
	<div data-n="b" onclick={values['b onclick']} onwheel={values['b onwheel']}>b</div>
</div>
