<script>
	import C from './C.svelte';
	let { s = 1 } = $props();
</script>

<p className="a" htmlFor="b"></p>
<svelte:element this={'p'} className="a" htmlFor={s}></svelte:element>
<C className="a" htmlFor="b" />
<p class="a" classname="b" htmlfor="c"></p>
