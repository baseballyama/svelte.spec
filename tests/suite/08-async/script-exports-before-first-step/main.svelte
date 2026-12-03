<script>
	const deferred = Promise.withResolvers();

	export function foo() {
		return 'foo';
	}

	export function release(value) {
		deferred.resolve(value);
	}

	const value = await deferred.promise;

	export function bar() {
		return value;
	}
</script>

<p>{value}</p>
