<script>
	export const version = 1;
	export function greet(name) {
		return 'hi ' + name;
	}
	export class K {}
	const local = 'l';
	export { local as alias };
</script>

<p>{version}</p>
