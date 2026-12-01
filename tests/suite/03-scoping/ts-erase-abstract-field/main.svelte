<script lang="ts">
	abstract class Base {
		abstract x: number;
	}
	class Impl extends Base {
		get x() {
			return 1;
		}
	}
	const impl = new Impl();
	const own = Object.keys(impl).length;
</script>

<p>{impl.x} {own}</p>
