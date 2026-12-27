<script>
	class Json {
		toJSON() {
			return { a: 1 };
		}
	}
	class Plain {
		x = 1;
	}

	const same = [[], {}, new Json(), new Map(), new Set(), new Date(5), new Plain()].map((value) =>
		((copy) => copy[0] === copy[1])($state.snapshot([value, value]))
	);
</script>

<p>{same.join(' ')}</p>
