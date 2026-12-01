<script>
	let visible = $state(true);
	let other = $state(false);
</script>

<button onclick={() => (visible = !visible)}>toggle</button>
<button onclick={() => (other = !other)}>other</button>
<output>{#if visible}<span>a</span>{:else if other}<span>b</span>{:else}<span>c</span>{/if}</output>
