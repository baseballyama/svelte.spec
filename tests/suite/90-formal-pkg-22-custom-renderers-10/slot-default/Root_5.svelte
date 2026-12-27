<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import Box_5 from './Box_5.svelte';
	import In_5 from './In_5.svelte';
	import None_5 from './None_5.svelte';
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
<Box_5 m={n} show={on}>default <c title={n}>{n}</c><In_5 q={n} /></Box_5><None_5 m={n} />
