<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import Box_1 from './Box_1.svelte';
	import In_1 from './In_1.svelte';
	import None_1 from './None_1.svelte';
	let n = '1';
	let on = 'x';
	export function set() {
		n = ((n ?? '') + ('+' ?? ''));
	}
	export function off() {
		on = '';
	}
	export function again() {
		on = 'x';
	}
</script>
<Box_1 m={n} show={on}>default <c title={n}>{n}</c><In_1 q={n} /></Box_1><None_1 m={n} />
