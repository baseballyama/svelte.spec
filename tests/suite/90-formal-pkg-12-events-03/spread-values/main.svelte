<script>
	import { events, fn } from './page.js';

	export const page = events;

	let objects = $state.raw({
		a: {
			onclick: null,
			onwheel: undefined,
			onmyevent: fn('a 1'),
			lang: 'en'
		},
		b: {
			onclick: fn('b 1'),
			onwheel: fn('b 1'),
			onmyeventcapture: undefined,
			onclickcapture: null
		}
	});

	export function spread(name, key, value) {
		objects = { ...objects, [name]: { ...objects[name], [key]: value } };
	}
</script>

<div data-n="a" {...objects.a}>
	<div data-n="b" title="t" {...objects.b}>b</div>
</div>
