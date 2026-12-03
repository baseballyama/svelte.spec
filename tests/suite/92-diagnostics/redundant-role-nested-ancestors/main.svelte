<script>
	import Widget from './Widget.svelte';
</script>

<section><Widget><header role="banner"></header></Widget></section>
<article>{#snippet s()}<footer role="contentinfo"></footer>{/snippet}</article>
<section><div><header role="banner"></header></div></section>
<nav><footer role="contentinfo"></footer></nav>
