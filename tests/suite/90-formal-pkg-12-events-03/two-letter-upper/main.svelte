<script>
	import { events, fn, log } from './page.js';

	export const page = events;

	let objects = $state.raw({
		a: {
			ON: 'one',
			title: 't'
		},
		b: {
			ON: 'one'
		},
		d: {
			ON: fn('d ON'),
			on: fn('d on')
		},
		e: {
			ON: true
		}
	});

	export function spread(name, key, value) {
		objects = { ...objects, [name]: { ...objects[name], [key]: value } };
	}
</script>

<div data-n="a" {...objects.a}>a</div>
<svg><g data-n="b" {...objects.b}></g></svg>
<svelte:element this="div" data-n="c" ON="one" on={() => log('c on')}>c</svelte:element>
<div data-n="d" {...objects.d}>d</div>
<div data-n="e" {...objects.e}>e</div>
