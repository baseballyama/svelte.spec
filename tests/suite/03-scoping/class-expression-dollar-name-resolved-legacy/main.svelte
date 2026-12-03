<script>
	function make() {
		let $C = 1;
		const c = class $C {
			static self() {
				return $C === c;
			}
		};
		return [c, $C];
	}
	const [c, outer] = make();
</script>

<p>{c.name} {c.self()} {outer}</p>
