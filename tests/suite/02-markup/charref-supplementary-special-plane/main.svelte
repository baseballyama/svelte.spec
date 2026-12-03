<!-- the expression chunks make the implementation decode the references (static text may be decoded by the host HTML parser) -->
<script>
	let { e = '' } = $props();
</script>

<p data-a="&#xE0001;|&#xE007F;|&#xE0100;|&#xE01EF;|&#x10000;|&#x2FFFF;{e}">&#xE0001;|&#xE007F;|&#xE0100;|&#xE01EF;|&#x10000;|&#x2FFFF;{e}</p>
