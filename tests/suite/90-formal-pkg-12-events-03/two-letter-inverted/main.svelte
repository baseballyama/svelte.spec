<script>
	import { events, fn, log } from './page.js';

	export const page = events;

	let objects = $state.raw({
		a: {
			oN: 'one',
			title: 't'
		},
		b: {
			oN: 'one'
		},
		d: {
			oN: fn('d oN'),
			on: fn('d on')
		},
		e: {
			oN: true
		}
	});

	export function spread(name, key, value) {
		objects = { ...objects, [name]: { ...objects[name], [key]: value } };
	}
</script>

<div data-n="a" {...objects.a}>a</div>
<svg><g data-n="b" {...objects.b}></g></svg>
<svelte:element this="div" data-n="c" oN="one" on={() => log('c on')}>c</svelte:element>
<div data-n="d" {...objects.d}>d</div>
<div data-n="e" {...objects.e}>e</div>
