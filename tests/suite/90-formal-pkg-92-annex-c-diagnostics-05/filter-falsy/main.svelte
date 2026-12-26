<script>
	import C from './C.svelte';
	let n = $state(1);
</script>

<C a="{n}" />
{#if n} {/if}
<p is="a-b">x</p>
<img src="a">
<p accesskey="a" tabindex="5"></p>
{#if true}<svelte:element this={'b'} role="foo"></svelte:element><a href="#">x</a>{/if}
<marquee>x</marquee>
<h1></h1>
<img src="a">
