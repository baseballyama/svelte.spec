<script>
	import Text from './Text.svelte';
	import Two from './Two.svelte';
	import Items from './Items.svelte';
	import Row from './Row.svelte';
	import Nothing from './Nothing.svelte';
</script><output>a<Text /><Two />b<ul><li>1</li><Items /><li>4</li></ul><table><tbody><Row /><tr><td>r</td></tr><Row /></tbody></table><p><Nothing /></p><p>c<Nothing />d</p><Text /><Text />{#if true}<Two />e{/if}<Nothing /></output>