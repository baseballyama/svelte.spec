<script>
	import Div from './Div.svelte';
</script>

<div>
	<a href="/"><span>Hello</span></a>
</div>
<div>
	{#snippet test()}
		<a href="/"><span>Hello</span></a>
	{/snippet}
	{@render test()}
</div>
<Div>
	<a href="/"><span>Hello</span></a>
</Div>
<a href="/"><svg></svg></a>
