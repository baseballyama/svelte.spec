<script lang="ts">
	let n = $state(0);
	let color = $state('red');
	let first = $state(true);

	function make(label: string) {
		return (node: Element) => {
			console.log('attach', label);
			$effect(() => {
				console.log('effect', label, color);
				return () => console.log('effect cleanup', label);
			});
			return () => console.log('cleanup', label);
		};
	}
</script>

<button onclick={() => n++}>n</button>
<button onclick={() => (first = !first)}>swap</button>
<button onclick={() => (color = color === 'red' ? 'blue' : 'red')}>color</button>
<div {@attach (node) => make('tracked ' + n)(node)}></div>
<p {@attach first ? make('first') : make('second')}></p>
