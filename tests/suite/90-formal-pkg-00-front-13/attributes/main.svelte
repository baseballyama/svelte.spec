<script>
	import C from './C.svelte';

	let { x } = $props();
	let onclick = () => {};
</script>

<p is="a-b" className="a" htmlFor="b" a:b="c" d:e={x}>a<b is="c-d">b</b></p>
<C className="a" a:b="1" c="{x}" d='{x}' e="{x} " f={x} g="a" />
<c-d a="{x}" />
<b a="{x}" xlink:href="a" xml:lang="en"></b>
<button {onclick} {onfocus} onblur={onblur} onkeyup={onkeydown}>a</button>
<!-- svelte-ignore attribute_avoid_is, attribute_quoted -->
<p is="e-f" className="b"><C a="{x}" /></p>
<svelte:element this={x} is="g-h" />
