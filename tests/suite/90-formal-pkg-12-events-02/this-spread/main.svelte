<script>
	import { called, dispatch, fn } from './calls.js';

	export const page = { dispatch, fn };

	let objects = $state.raw({
		a: { onclick: fn('a'), onclickcapture: fn('a-capture'), onwheel: fn('a-wheel') },
		b: { onclick: fn('b'), onwheel: fn('b-wheel'), onwheelcapture: fn('b-wheel-capture'), ontouchstart: fn('b-touch') }
	});
	export function spread(name, key, value) {
		objects = { ...objects, [name]: { ...objects[name], [key]: value } };
	}
</script>

<div data-n="a" {...objects.a}>
	<div data-n="b" {...objects.b}>
		<div data-n="c" onclick={function (...args) { called('c', this, args); }}>c</div>
	</div>
</div>
