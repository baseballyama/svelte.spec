<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import Box_6 from './Box_6.svelte';
	import In_6 from './In_6.svelte';
	import None_6 from './None_6.svelte';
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
<Box_6 m={n} show={on}>default <c title={n}>{n}</c><In_6 q={n} /></Box_6><None_6 m={n} />
