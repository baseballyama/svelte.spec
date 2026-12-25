export const read = () => $svelteSpecPkg;
export const write = (v) => {
	$svelteSpecPkg = v;
};
export function nested(svelteSpecPkg) {
	return [$svelteSpecPkg, svelteSpecPkg];
}
