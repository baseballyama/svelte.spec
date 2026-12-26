<script>
	import C from './C.svelte';
	export let s = 1;
</script>

<p a=b{s} c={s}{s} d={s, s} e="{s, s}"></p>
<C a=b{s} d={s, s} e="{s}" />
<x-a e="{s}"></x-a>
<svelte:element this={'p'} a=b{s} d={s, s}></svelte:element>
