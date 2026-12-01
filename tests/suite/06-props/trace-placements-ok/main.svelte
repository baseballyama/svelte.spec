<script>
	let count = $state(0);
	function a() {
		$inspect.trace();
		return count;
	}
	const b = function () {
		$inspect.trace('b');
	};
	const c = () => {
		$inspect.trace();
	};
	async function d() {
		$inspect.trace();
	}
	const o = {
		m() {
			$inspect.trace();
		}
	};
	class K {
		m() {
			$inspect.trace();
		}
	}
	$effect(() => {
		$inspect.trace();
		count;
	});
</script>

<button onclick={() => {
	$inspect.trace();
	count++;
}}>{a()}</button>
