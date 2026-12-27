<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import Box_1 from './Box_1.svelte';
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
<Box_1 m={n} show={on} let:item let:other={o}><c title={item}>{n}{item}{o}</c><s let:item slot="side">{item}{n}</s><svelte:fragment slot="frag" let:item={k}>{k}<t>{n}</t></svelte:fragment></Box_1><None_1 m={n} />
