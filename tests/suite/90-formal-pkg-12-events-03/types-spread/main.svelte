<script>
	import { events, fn } from './page.js';

	export const page = events;

	let objects = $state.raw({
		a: {
			onclick: fn('a onclick'),
			onClick: fn('a onClick'),
			onCLICK: fn('a onCLICK'),
			onmyevent: fn('a onmyevent'),
			onmyEvent: fn('a onmyEvent'),
			onMyEvent: fn('a onMyEvent'),
			'onmy-event': fn('a onmy-event'),
			'onfoo-bar': fn('a onfoo-bar'),
			'onfoo:bar': fn('a onfoo:bar'),
			'on-x': fn('a on-x'),
			onon: fn('a onon'),
			onxCapture: fn('a onxCapture')
		}
	});
</script>

<div data-n="a" {...objects.a}>a</div>
