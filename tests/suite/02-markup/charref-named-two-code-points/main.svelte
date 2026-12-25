<!-- the expression chunks make the implementation decode the references (static text may be decoded by the host HTML parser) -->
<script>
	let { e = '' } = $props();
</script>

<p data-a="&NotEqualTilde;|&fjlig;|&nvlt;|&bne;{e}">&NotEqualTilde;|&fjlig;|&nvlt;|&bne;{e}</p>
