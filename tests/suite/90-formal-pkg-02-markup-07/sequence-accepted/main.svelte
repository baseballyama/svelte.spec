<script>
	import C from './C.svelte';
	let { s = 1 } = $props();
</script>

<p a={(s, s)} b="{(s, s)}" c="x{s, s}" d="{s, s}{s}"></p>
<svelte:element this={'p'} a={(s, s)} c="x{s, s}"></svelte:element>
