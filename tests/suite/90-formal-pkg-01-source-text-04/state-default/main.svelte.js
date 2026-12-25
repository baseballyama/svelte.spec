let s = $state(1);
export const set = (v) => {
	({ a: [s] } = v);
};
export default s;
