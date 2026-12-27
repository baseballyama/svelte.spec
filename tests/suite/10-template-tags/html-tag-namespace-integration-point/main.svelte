<script>
	let markup = $state('<x-a>1</x-a>');
</script>

<button onclick={() => (markup = '<x-a>2</x-a>')}>change</button>
<svg><desc>{@html markup}</desc><title>{@html markup}</title><g>{@html markup}</g></svg>
<svg>{@html '<foreignObject><x-a>3</x-a></foreignObject>'}</svg>
<math><mi>{@html markup}</mi><mrow>{@html markup}</mrow></math>
