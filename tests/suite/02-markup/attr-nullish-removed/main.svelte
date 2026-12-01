<script>
	let v = $state('a');
</script>

<button onclick={() => (v = v === 'a' ? null : v === null ? undefined : 'a')}>go</button>
<div data-x={v} title={v}></div>
