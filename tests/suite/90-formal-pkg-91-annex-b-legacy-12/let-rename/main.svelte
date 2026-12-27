<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
	let v = 'parent';
</script>

<Child let:v={a} let:b={c} let:class={b}>{v}|{a}|{b}|{c}</Child><Child let:v={b} let:b={v}>{v}|{b}</Child><button onclick={() => { v = 'changed' }}>x</button>
