<script>
	let props = $state({ onping: function (...args) { console.log('A', this.nodeName, args.length); }, onclick: () => console.log('click A') });
	export function set(next) {
		props = next;
	}
</script>

<p {...props}></p>
