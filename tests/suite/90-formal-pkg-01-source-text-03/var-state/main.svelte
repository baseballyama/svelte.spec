<script>
	export var { a, ...b } = $state({ a: 1 });
	b.c = 1;
</script>

<p>text</p>
