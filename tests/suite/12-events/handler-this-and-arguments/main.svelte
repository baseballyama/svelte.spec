<script>
	const obj = {
		method() {
			console.log('method', this === obj ? 'obj' : this.tagName);
		}
	};
	function log(name) {
		return function (...args) {
			console.log(name, this.tagName, args.length, args[0].type);
		};
	}
	const delegated = log('delegated');
	const direct = log('direct');
</script>

<button onclick={delegated}>a</button>
<p onping={direct}></p>
<button onclick={obj.method}>b</button>
