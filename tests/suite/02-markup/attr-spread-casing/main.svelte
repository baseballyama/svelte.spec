<script>
	const disabled = { dIsAbLeD: false };
	const readonly = { readonly: false };
	const readOnly = { readOnly: false };
	const on = { READONLY: true, Title: 't' };
</script>

<button {...disabled}>click me</button>
<input {...readonly} />
<input {...readOnly} />
<input {...on} />
