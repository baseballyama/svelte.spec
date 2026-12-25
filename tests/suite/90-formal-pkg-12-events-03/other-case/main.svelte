<script>
	import { events, fn, log } from './page.js';

	export const page = events;

	let values = $state.raw({
		'c OnClick': fn('c OnClick')
	});

	let objects = $state.raw({
		a: {
			OnClick: fn('a OnClick'),
			ONCLICK: fn('a ONCLICK'),
			oNclick: fn('a oNclick'),
			Onclick: fn('a Onclick'),
			OnclickCapture: fn('a OnclickCapture'),
			ONmyevent: fn('a ONmyevent'),
			'On-x': 'text',
			ONE: 'text',
			oNx: true,
			once: fn('a once'),
			o: 'o',
			no: 'no'
		},
		b: {
			OnClick: fn('b OnClick'),
			oNx: 'text',
			onclick: fn('b onclick')
		}
	});

	export function spread(name, key, value) {
		objects = { ...objects, [name]: { ...objects[name], [key]: value } };
	}
</script>

<div data-n="a" {...objects.a}>a</div>
<svelte:element this="div" data-n="b" {...objects.b}>b</svelte:element>
<svelte:element this="div" data-n="c" Onfoo="text" OnClick={values['c OnClick']} onclick={() => log('c onclick')}>c</svelte:element>
