<script>
	let { v } = $props();
</script>

<input {...{ disabled: v, readonly: v, REQUIRED: v, multiple: v }}>
<button {...{ disabled: v, formnovalidate: v }}>b</button>
<form {...{ novalidate: v }}></form>
<video {...{ loop: v, controls: v }}></video>
<select {...{ multiple: 1 }}><option {...{ selected: v, disabled: v }}>a</option></select>
<ol {...{ hidden: v }} reversed={v}></ol>
