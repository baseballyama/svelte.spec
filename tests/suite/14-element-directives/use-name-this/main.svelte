<script>
	const a = {
		b(node) {
			console.log('optional', this === a);
		}
	};
	const c = {
		d: {
			e(node) {
				console.log('optional chain', this === c.d);
			}
		}
	};
	const lib = {
		'my-action'(node) {
			console.log('computed', this === lib);
		}
	};
	const deep = {
		inner: {
			'x-y'(node) {
				console.log('computed nested', this === deep.inner);
			}
		}
	};
</script>

<p use:a?.b></p>
<p use:c?.d?.e></p>
<p use:lib.my-action></p>
<p use:deep.inner.x-y></p>
