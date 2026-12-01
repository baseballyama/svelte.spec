<script>
	let value = $state('red');
</script>

<button onclick={() => (value = value === 'red' ? null : value === null ? '' : value === '' ? undefined : 'red')}>next</button>
<p style:color={value} style:left={null} style:top={undefined} style:right=""></p>
