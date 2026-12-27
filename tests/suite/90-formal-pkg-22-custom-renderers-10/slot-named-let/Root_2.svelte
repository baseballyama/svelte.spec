<svelte:options runes={false} customRenderer="./z.js" />
<script>
	import Box_2 from './Box_2.svelte';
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
<Box_2 m={n} show={on} let:item let:other={o}><c title={item}>{n}{item}{o}</c><s let:item slot="side">{item}{n}</s><svelte:fragment slot="frag" let:item={k}>{k}<t>{n}</t></svelte:fragment></Box_2><None_2 m={n} />
