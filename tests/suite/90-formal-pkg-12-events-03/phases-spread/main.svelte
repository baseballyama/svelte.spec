<script>
	import { events, fn } from './page.js';

	export const page = events;

	let objects = $state.raw({
		a: {
			onclick: fn('a onclick'),
			onclickcapture: fn('a onclickcapture'),
			onwheel: fn('a onwheel'),
			onwheelcapture: fn('a onwheelcapture'),
			onmyevent: fn('a onmyevent'),
			onmyeventcapture: fn('a onmyeventcapture'),
			oncapturecapture: fn('a oncapturecapture')
		},
		c: {
			onclick: fn('c onclick'),
			onclickcapture: fn('c onclickcapture'),
			onwheel: fn('c onwheel'),
			onwheelcapture: fn('c onwheelcapture'),
			onmyevent: fn('c onmyevent'),
			onmyeventcapture: fn('c onmyeventcapture'),
			oncapturecapture: fn('c oncapturecapture')
		}
	});
</script>

<div data-n="a" {...objects.a}>
	<div data-n="b">
		<div data-n="c" {...objects.c}>c</div>
	</div>
</div>
