<script>
	const value = 'line1\nline2';
	const spread = { name: 'field', value };
	let hidden = $state({ value, type: 'hidden' });
</script>

<input {...spread} type="hidden" />
<input type="hidden" {...spread} />
<input {...hidden} />
<button onclick={() => (hidden = { value: 'a\nb', type: 'hidden' })}>go</button>
