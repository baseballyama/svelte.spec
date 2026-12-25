<script module>
	import { element } from './page.js';

	// the setters record each call
	element('f12e03-custom-element-spread-defined', ['onclick', 'onmyevent', 'onclickcapture', 'onfoo', 'onfoocapture', 'label']);
</script>

<script>
	import { events, fn, log } from './page.js';

	export const page = events;

	let objects = $state.raw({
		a: {
			onclick: fn('a onclick'),
			onclickcapture: fn('a onclickcapture'),
			onmyevent: fn('a onmyevent'),
			'onmy-event': fn('a onmy-event'),
			label: 'l'
		}
	});

	export function spread(name, key, value) {
		objects = { ...objects, [name]: { ...objects[name], [key]: value } };
	}
</script>

<f12e03-custom-element-spread-defined data-n="a" onfoo={() => log('a onfoo')} {...objects.a}>a</f12e03-custom-element-spread-defined>
