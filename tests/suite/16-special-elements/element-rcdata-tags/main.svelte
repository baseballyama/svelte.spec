<script>
	let text = $state('a<b&c</title>');
</script>

<svelte:element this={'title'}>{text}</svelte:element>
<svelte:element this={'textarea'}>{text}</svelte:element>
<button onclick={() => (text = '&lt;x>')}>change</button>
