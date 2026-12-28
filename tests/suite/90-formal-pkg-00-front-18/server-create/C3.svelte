<script>
	import { run, x } from './run.js';

	run(99, () => x[2](2));
	run(99, () => x[1]());
</script>
