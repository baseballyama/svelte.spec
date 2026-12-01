<script>
	let detail = $state('');
</script>

<div onmessage-received={(e) => (detail = e.detail)}></div>
<output>{detail}</output>
