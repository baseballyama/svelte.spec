<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import Box_2 from './Box_2.svelte';
	import In_2 from './In_2.svelte';
	import None_2 from './None_2.svelte';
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
<Box_2 m={n} show={on}>default <c title={n}>{n}</c><In_2 q={n} /></Box_2><None_2 m={n} />
