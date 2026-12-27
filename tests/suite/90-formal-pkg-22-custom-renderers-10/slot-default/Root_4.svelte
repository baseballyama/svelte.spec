<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import Box_4 from './Box_4.svelte';
	import In_4 from './In_4.svelte';
	import None_4 from './None_4.svelte';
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
<Box_4 m={n} show={on}>default <c title={n}>{n}</c><In_4 q={n} /></Box_4><None_4 m={n} />
