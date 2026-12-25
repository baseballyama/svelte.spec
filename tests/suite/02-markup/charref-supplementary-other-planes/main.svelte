<!-- the expression chunks make the implementation decode the references (static text may be decoded by the host HTML parser) -->
<script>
	let { e = '' } = $props();
</script>

<p data-a="&#x30EDD;|&#x40000;|&#xE0080;|&#xF0001;|&#x10FFFD;|&#983041;{e}">&#x30EDD;|&#x40000;|&#xE0080;|&#xF0001;|&#x10FFFD;|&#983041;{e}</p>
