<script>
	let title = $state('x');
</script>

<button onclick={() => (title = 'y')}>change</button>
<input {...{ defaultValue: 'd', value: undefined, title }} />
<input {...{ defaultValue: 'd', value: undefined, title }} />
